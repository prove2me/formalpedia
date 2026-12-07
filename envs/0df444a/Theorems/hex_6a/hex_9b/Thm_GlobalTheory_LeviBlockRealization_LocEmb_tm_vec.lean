-- Prove2me | Theorems.hex_6a.hex_9b.Thm_GlobalTheory_LeviBlockRealization_LocEmb_tm_vec
-- name    : GlobalTheory.LeviBlockRealization.LocEmb.tm_vec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:28:18.120867+00:00
-- url     : https://prove2.me/theorems/6a9ba04f-9b45-5046-9cce-905aaf50df43
-- title:
--   Loc Emb: tm vec
-- statement:
--   The Loc Emb construction uses the tm vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalMatrixDiagonalColumnAction.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalMatrixDiagonalColumnAction.lean#L54-L60

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_cb.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatrixDiagonalColumnAction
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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.LeviBlockRealization GlobalTheory.LeviBlockRealization.LocEmb
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R R' : Type} [CommRing R] [Algebra F R] [CommRing R']
  [Algebra F R']

theorem GlobalTheory.LeviBlockRealization.LocEmb.tm_vec {n : ℕ} (φ : R →ₐ[F] R') (A : Matrix (Fin n) (Fin n) (R ⊗[F] E)) (z : Fin n → E)
    (h : A.map (tm E φ) *ᵥ (fun k => inclR (F := F) R' (z k)) = fun k => inclR (F := F) R' (z k)) (k : Fin n) :
    tm E φ ((A *ᵥ (fun k => inclR (F := F) R (z k))) k) = tm E φ (inclR (F := F) R (z k)) := by sorry
