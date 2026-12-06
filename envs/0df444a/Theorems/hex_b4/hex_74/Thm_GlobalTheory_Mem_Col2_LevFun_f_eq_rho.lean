-- Prove2me | Theorems.hex_b4.hex_74.Thm_GlobalTheory_Mem_Col2_LevFun_f_eq_rho
-- name    : GlobalTheory.Mem.Col2.LevFun.f_eq_rho
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:18:18.270813+00:00
-- url     : https://prove2.me/theorems/b474efcc-f6f0-5c07-8413-8754d7a86846
-- title:
--   Lev Fun: f eq rho
-- statement:
--   The Lev Fun construction uses the f eq rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartTiedLevelChain.lean#L152-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartTiedLevelChain.lean#L152-L209

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalLevelVectorLaws
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_32.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTiedLevelChain
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevFun
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {P : HeightOneSpectrum (𝓞 E)} {v : HeightOneSpectrum (𝓞 F)}
variable (hc : CMData F E) {n : ℕ} [NeZero n] {ST : Finset (HeightOneSpectrum (𝓞 E))} {π : 𝓞 E}

theorem GlobalTheory.Mem.Col2.LevFun.f_eq_rho (h : BasePi ST π) (hP : P ∈ ST) (hov : IsOver v P) {SG Q : Finset (HeightOneSpectrum (𝓞 E))}
    {p : DecoF E n ST SG Q} {y k : GL (Fin n) (AfE F E)} (hp : IsPtOf hc (y * k) p)
    (hk : ∀ j, HasRes P (adAt F P ((k⁻¹ : GL (Fin n) (AfE F E)).1 (lastIdx n) j))
      (if j = lastIdx n then Ideal.Quotient.mk P.asIdeal (cO E π) else 0))
    (z : Fin n → E) (s : 𝓞 E) (hs : s • z ∈ p.deco.1.N)
    (hz : ((bc (prV (E := E) v) y)⁻¹).1 *ᵥ (fun a => inclE (F := F) (v.adicCompletion F) (z a)) ∈ baseDualV hc n ST v)
    (hm : inclE (F := F) (v.adicCompletion F) (star (π : E)) *
      (((bc (prV (E := E) v) y)⁻¹).1 *ᵥ (fun a => inclE (F := F) (v.adicCompletion F) (z a))) (lastIdx n) ∈ intV E v) :
    p.deco.1.f ⟨P, hP⟩ (s • z) = Ideal.Quotient.mk P.asIdeal s * rll_rho v P ⟨_, hm⟩ := by sorry
