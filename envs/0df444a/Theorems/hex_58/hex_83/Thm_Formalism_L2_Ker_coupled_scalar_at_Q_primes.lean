-- Prove2me | Theorems.hex_58.hex_83.Thm_Formalism_L2_Ker_coupled_scalar_at_Q_primes
-- name    : Formalism.L2.Ker.coupled_scalar_at_Q_primes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T18:00:01.062222+00:00
-- url     : https://prove2.me/theorems/588369d5-fb34-5f19-8b2b-d5061630fde7
-- title:
--   Ker: coupled scalar at Q primes
-- statement:
--   The Ker construction uses the coupled scalar at Q primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L744-L763
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L744-L763

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Theorems.hex_aa.hex_b7.Thm_Formalism_MainNotions_GL3Columns_IsRatU_inv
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

theorem Formalism.L2.Ker.coupled_scalar_at_Q_primes (hS : QSep Pr sel mu) (b : L.β (m2 + 1)) (P : LevFam X.E X.K R.r Pr.vGs)
    (g : FrmG (L.levG (m2 + 1) b) (L.levQ (m2 + 1) b)) (g₁ : ↥(rowTy Ch sel mu P).inv.grp) :
    ((((rowTy Ch sel mu P).inv.chr g₁)⁻¹ * (((L.levG (m2 + 1) b).chr g.2.1)⁻¹ * ((L.levQ (m2 + 1) b).chr g.2.2)⁻¹) : X.Kˣ) : X.K) =
      ∏ w : rowSG Pr sel mu,
        (((((rowTy Ch sel mu P).inv w).lam ⟨(g₁.1 : GLG X.E (R.N R.m - 1) (rowSG Pr sel mu)) w, g₁.2 w (Set.mem_univ w)⟩)⁻¹ : X.Kˣ) : X.K) *
          (if hw : w.1 ∈ Pr.vGs then
            ((((L.levG (m2 + 1) b ⟨w.1, hw⟩).lam ⟨(g.2.1 : GLG X.E (R.N (m2 + 1)) Pr.vGs) ⟨w.1, hw⟩, g.2.1.2 _ (Set.mem_univ _)⟩)⁻¹ : X.Kˣ) : X.K)
          else
            ((((L.levQ (m2 + 1) b ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩).lam
              ⟨(g.2.2 : GLQ X.E (R.N (m2 + 1)) (QE sel (mu : Chr X.F X.E X.K))) ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩,
                g.2.2.2 _ (Set.mem_univ _)⟩)⁻¹ : X.Kˣ) : X.K)) := by sorry
