-- Prove2me | Theorems.hex_d5.hex_01.Thm_GlobalTheory_ThK_SquareIntegrability_unitary_of_map_inclR
-- name    : GlobalTheory.ThK.SquareIntegrability.unitary_of_map_inclR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:42:43.751559+00:00
-- url     : https://prove2.me/theorems/d501f111-288c-54ee-b143-02f92a9223dd
-- title:
--   Square Integrability: unitary of map incl R
-- statement:
--   The Square Integrability construction uses the unitary of map incl R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnSqFundamentalDomain.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnSqFundamentalDomain.lean#L13-L28

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_8d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSqFundamentalDomain
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.SquareIntegrability.unitary_of_map_inclR (σ : E →ₐ[F] E) (n : ℕ) (J' : Matrix (Fin n) (Fin n) E) (m : GL (Fin n) E)
    (g : GL (Fin n) (AF F ⊗[F] E)) (hg : g = Matrix.GeneralLinearGroup.map (inclR (F := F) (E := E) (AF F)) m)
    (h : Formalism.UG.cT (sigR (AF F) σ) (g : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)) * JR (AF F) J' *
      (g : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)) = JR (AF F) J') :
    Formalism.UG.cT (σ : E →+* E) (m : Matrix (Fin n) (Fin n) E) * J' * m = J' := by sorry
