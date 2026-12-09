-- Prove2me | Theorems.hex_4a.hex_2a.Thm_Formalism_L2_Ker_rowTy_inv_lamQ
-- name    : Formalism.L2.Ker.rowTy_inv_lamQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:01:36.250203+00:00
-- url     : https://prove2.me/theorems/4a2a6f9b-0840-5569-b7a8-1e93d0cfc756
-- title:
--   Ker: row Ty inv lam Q
-- statement:
--   The Ker construction uses the row Ty inv lam Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L470-L485
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L470-L485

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
open Classical

theorem Formalism.L2.Ker.rowTy_inv_lamQ (P : LevFam X.E X.K R.r Pr.vGs) (w : rowSG Pr sel mu) (hw : w.1 ∉ Pr.vGs)
    (H : GL (Fin (R.N R.m - 1)) (𝓞 X.E ⧸ w.1.asIdeal)) (hH : H ∈ ((rowTy Ch sel mu P).inv w).H) :
    ∃ hH' : H ∈ HQ (𝓞 X.E ⧸ w.1.asIdeal) (R.N R.m - 1) R.r (R.m * R.t),
      ((rowTy Ch sel mu P).inv w).lam ⟨H, hH⟩ =
        lamQ (resChar (mu : Chr X.F X.E X.K) w.1) (R.N R.m - 1) R.r (R.m * R.t) ⟨H, hH'⟩ := by sorry
