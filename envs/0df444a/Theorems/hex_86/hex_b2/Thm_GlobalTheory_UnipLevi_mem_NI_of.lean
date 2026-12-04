-- Prove2me | Theorems.hex_86.hex_b2.Thm_GlobalTheory_UnipLevi_mem_NI_of
-- name    : GlobalTheory.UnipLevi.mem_NI_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:59:16.166891+00:00
-- url     : https://prove2.me/theorems/86b2740b-7b68-584e-836d-2a128a2d239f
-- title:
--   Unip Levi: mem NI of
-- statement:
--   The Unip Levi construction uses the mem NI of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentLeviMatrixActionIdentity.lean#L402-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentLeviMatrixActionIdentity.lean#L402-L423

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_91.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentLeviMatrixActionIdentity
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnipLevi
open Formalism.UG
variable {R : Type} [CommRing R]

theorem GlobalTheory.UnipLevi.mem_NI_of {D : D7} (V : HSp D) {r : ℕ} (C : Matrix (Fin V.rank) (Fin r) D.host.E) (m : GA D V)
    (M : Matrix (Fin V.rank) (Fin V.rank) (AF D.host.F ⊗[D.host.F] D.host.E)) (hm : (matHom V m).1 = M) (Z : Matrix (Fin r) (Fin V.rank) (AF D.host.F ⊗[D.host.F] D.host.E))
    (hMc : HMul.hMul (M - 1) (C.map (incA D)) = 0)
    (hcM : HMul.hMul (HMul.hMul (cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF D.host.F) D.sp.cm.sig) (C.map (incA D)))
      (V.gram.map (incA D))) (M - 1) = 0)
    (hMx : ∀ x : Fin V.rank → (AF D.host.F ⊗[D.host.F] D.host.E),
      (HMul.hMul (cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF D.host.F) D.sp.cm.sig) (C.map (incA D))) (V.gram.map (incA D))) *ᵥ x = 0 →
        (M - 1) *ᵥ x = (C.map (incA D)) *ᵥ (Z *ᵥ x)) :
    m ∈ NI V C := by sorry
