-- Prove2me | Theorems.hex_b1.hex_3b.Thm_Formalism_L2_Ker_xi_localQ
-- name    : Formalism.L2.Ker.xi_localQ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T19:06:23.304774+00:00
-- url     : https://prove2.me/theorems/b13bcc5f-9f99-55db-be0a-e2dfeb1d0473
-- title:
--   Ker: xi local Q
-- statement:
--   The Ker construction uses the xi local Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/KerHypAll.lean#L173-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/KerHypAll.lean#L173-L198

import Mathlib
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (A : Amb X) (u : Pr.Word) (m2 : ℕ)
open Classical

theorem Formalism.L2.Ker.xi_localQ (i : ℕ) (al : L.β i) (be : L.β (i + 1)) (hX : XiLaw Ch sel mu cst L i al be) (hXQ : XiLawQ Ch sel mu cst L i al be)
    (g : FrmG (L.levG i al) (L.levQ i al)) (g' : FrmG (L.levG (i + 1) be) (L.levQ (i + 1) be)) (w : rowSG Pr sel mu)
    (κ : ↥(GLint X.E (R.N i) w.1)) (κ' : ↥(GLint X.E (R.N (i + 1)) w.1))
    (hκr : ∀ hw : w.1 ∈ Pr.vGs, ∀ x ∈ stdAt X.E (R.N i) w.1, redV w.1 (κ.1 x) =
      (((g.2.1 : GLG X.E (R.N i) Pr.vGs) ⟨w.1, hw⟩)⁻¹ : GL _ _).1.mulVec (redV w.1 x))
    (hκQ : ∀ hw : w.1 ∉ Pr.vGs, κ = ((g.2.2 : GLQ X.E (R.N i) (QE sel (mu : Chr X.F X.E X.K))) ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩)⁻¹)
    (hκr' : ∀ hw : w.1 ∈ Pr.vGs, ∀ x ∈ stdAt X.E (R.N (i + 1)) w.1, redV w.1 (κ'.1 x) =
      (((g'.2.1 : GLG X.E (R.N (i + 1)) Pr.vGs) ⟨w.1, hw⟩)⁻¹ : GL _ _).1.mulVec (redV w.1 x))
    (hκQ' : ∀ hw : w.1 ∉ Pr.vGs, κ' = ((g'.2.2 : GLQ X.E (R.N (i + 1)) (QE sel (mu : Chr X.F X.E X.K))) ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩)⁻¹)
    (y : HomE X.E (R.N i) (R.N (i + 1))) :
    rhoS Ch sel mu i w (LinearEquiv.det κ.1 : X.Eˣ) * rhoT Ch sel mu i w (LinearEquiv.det κ'.1 : X.Eˣ) *
        XiAt Ch sel mu cst i w (L.h i al w) (L.h (i + 1) be w) (κ'.1.symm.toLinearMap ∘ₗ y ∘ₗ κ.1.toLinearMap) =
      locChr sel mu (L.levG (i + 1) be) (L.levQ (i + 1) be) g' w * (locChr sel mu (L.levG i al) (L.levQ i al) g w)⁻¹ *
        XiAt Ch sel mu cst i w (L.h i al w) (L.h (i + 1) be w) y := by sorry
