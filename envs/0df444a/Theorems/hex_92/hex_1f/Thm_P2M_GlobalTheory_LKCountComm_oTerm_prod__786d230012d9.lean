-- Prove2me | Theorems.hex_92.hex_1f.Thm_P2M_GlobalTheory_LKCountComm_oTerm_prod__786d230012d9
-- name    : P2M_GlobalTheory_LKCountComm_oTerm_prod__786d230012d9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:10.180481+00:00
-- url     : https://prove2.me/theorems/921f4ab6-44c0-5646-b5fb-ac844eac777d
-- title:
--   P2 M Global Theory LKCount Comm o Term prod  786d230012d9: P2 M Global Theory LKCount Comm o Term prod  786d230012d9
-- statement:
--   The P2 M Global Theory LKCount Comm o Term prod  786d230012d9 construction uses the P2 M Global Theory LKCount Comm o Term prod  786d230012d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzPointCountOneClassCommensurable.lean#L95-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzPointCountOneClassCommensurable.lean#L95-L104

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOpenCompact
import Definitions.hex_39.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIdxRatio
import Definitions.hex_d1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPointCountOneClassCommensurable
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKCountComm
variable {G : Type} [Group G]
open GlobalTheory.BCT GlobalTheory.BCT.OrbProd GlobalTheory.LKCount.OrbKProd

theorem P2M_GlobalTheory_LKCountComm_oTerm_prod__786d230012d9 {G' : Type} [Group G'] (θ : G →* G) (θ' : G' →* G') (K : Subgroup G) (K' : Subgroup G')
    (δ : G) (δ' : G') (f : G → ℂ) (f' : G' → ℂ) (x : G) (x' : G') :
    oTerm (θ.prodMap θ') (K.prod K') ((twCent θ δ).prod (twCent θ' δ') ⊓ K.prod K') (δ, δ')
        (fun y => f y.1 * f' y.2) (x, x') =
      oTerm θ K (twCent θ δ ⊓ K) δ f x * oTerm θ' K' (twCent θ' δ' ⊓ K') δ' f' x' := by sorry

alias «GlobalTheory».«LKCountComm».«oTerm_prod'» := P2M_GlobalTheory_LKCountComm_oTerm_prod__786d230012d9
