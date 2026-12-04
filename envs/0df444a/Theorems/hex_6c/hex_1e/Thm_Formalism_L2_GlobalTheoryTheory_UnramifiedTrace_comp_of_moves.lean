-- Prove2me | Theorems.hex_6c.hex_1e.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_comp_of_moves
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.comp_of_moves
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:24:30.557032+00:00
-- url     : https://prove2.me/theorems/6c1ee26c-9005-5e55-9835-1bc763c3a8d1
-- title:
--   Unramified Trace: comp of moves
-- statement:
--   The Unramified Trace construction uses the comp of moves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/MulLatSupSpan.lean#L54-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/MulLatSupSpan.lean#L54-L136

import Definitions.hex_1d.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_TripMem
import Definitions.hex_f0.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnramifiedSameDiagonal_SameCommon
import Definitions.hex_e8.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_MulLatSupSpan
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up
import Theorems.hex_8d.hex_b8.Thm_Formalism_GrowthSums_KapPrime_u1
import Theorems.hex_0a.hex_72.Thm_Formalism_GrowthSums_KapPrime_u2
import Theorems.hex_98.hex_20.Thm_Formalism_GrowthSums_KapPrime_u3
import Theorems.hex_ef.hex_ca.Thm_Formalism_GrowthSums_KapPrime_u4
import Theorems.hex_1f.hex_dc.Thm_Formalism_GrowthSums_KapPrime_u5
import Theorems.hex_d6.hex_e7.Thm_Formalism_L2_Forms_Forms0_dn
import Theorems.hex_25.hex_35.Thm_Formalism_L2_Forms_Forms0_up
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.comp_of_moves (T : Forms0 D u) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls 0)
    (g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c))
    (γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)))
    (η : UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (κ : T.cls0.lev.U)
    (d1 : ∀ v', v' ≠ (T.atT.eV v).1 → bc (prV (E := D.host.E) v') η.1 = 1)
    (d2 : bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ.1 *
      (T.cls0.y ((D.fm u).dn 0 v c g)).1 = (T.cls0.y c).1 * η.1 * κ.1)
    (d3 : Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v) (mulLat γ.1.1 (Ld D u 0 (Nat.zero_le _) ((D.fm u).dn 0 v c g))) =
      Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v) (clsCrd D u 0 (Nat.zero_le _) c))
    (d4 : ∀ (x : ↥(Ld D u 0 (Nat.zero_le _) ((D.fm u).dn 0 v c g))) (hx : γ.1.1 *ᵥ x.1 ∈ Lk T.atT 0 (Nat.zero_le _) v c),
      (D.fm u).fv 0 v _ (T.lv0.pr v _ x) = g (T.lv0.prk v c ⟨_, hx⟩))
    (z : ↥(Ld D u 0 (Nat.zero_le _) ((D.fm u).dn 0 v c g)))
    (γ' : UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)))
    (η' : UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (κ' : T.cls0.lev.U)
    (u1 : ∀ v', v' ≠ (T.atT.eV v).1 → bc (prV (E := D.host.E) v') η'.1 = 1)
    (u2 : bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ'.1 *
      (T.cls0.y ((D.fm u).up 0 v ((D.fm u).dn 0 v c g) (T.lv0.pr v _ z))).1 =
        (T.cls0.y ((D.fm u).dn 0 v c g)).1 * η'.1 * κ'.1)
    (u3 : Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v) (mulLat γ'.1.1 (clsCrd D u 0 (Nat.zero_le _)
        ((D.fm u).up 0 v ((D.fm u).dn 0 v c g) (T.lv0.pr v _ z)))) =
      Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v) (Ld D u 0 (Nat.zero_le _) ((D.fm u).dn 0 v c g)))
    (u4 : Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v) (mulLat γ'.1.1 (Ld D u 0 (Nat.zero_le _)
        ((D.fm u).up 0 v ((D.fm u).dn 0 v c g) (T.lv0.pr v _ z)))) =
      Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v) (Ld D u 0 (Nat.zero_le _) ((D.fm u).dn 0 v c g) ⊔
        Submodule.span (𝓞 D.host.E) {(((D.mem u).A.T : ℕ) : D.host.E)⁻¹ • z.1}))
    (u5 : ∀ (x : ↥(Ld D u 0 (Nat.zero_le _) ((D.fm u).up 0 v ((D.fm u).dn 0 v c g) (T.lv0.pr v _ z))))
      (hx : (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • (γ'.1.1 *ᵥ x.1) ∈ Ld D u 0 (Nat.zero_le _) ((D.fm u).dn 0 v c g)),
      (D.fm u).fv 0 v _ (T.lv0.pr v _ x) = (D.fm u).fv 0 v _ (T.lv0.pr v _ ⟨_, hx⟩)) :
    IsCompMv T v c ((D.fm u).up 0 v ((D.fm u).dn 0 v c g) (T.lv0.pr v _ z)) (γ.1.1 *ᵥ z.1) g (γ * γ')
      (hcomp T η κ η') (κ * κ') := by sorry
