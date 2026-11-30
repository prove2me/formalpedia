-- Prove2me | Theorems.hex_bb.hex_4d.Thm_GlobalTheory_KeyOriginBC_comap_maximalIdeal_eq_origin
-- name    : GlobalTheory.KeyOriginBC.comap_maximalIdeal_eq_origin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:15:49.702144+00:00
-- url     : https://prove2.me/theorems/bb4d6140-4696-4983-b46c-30e1e189bb66
-- title:
--   Key Origin BC: comap maximal Ideal eq origin
-- statement:
--   The Key Origin BC construction uses the comap maximal Ideal eq origin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapMaximalIdealEqOrigin.lean#L322-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapMaximalIdealEqOrigin.lean#L322-L331

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorFiniteProjectiveBaseChange
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginBC

theorem GlobalTheory.KeyOriginBC.comap_maximalIdeal_eq_origin {T O : Type} [CommRing T] [IsLocalRing T] [CommRing O]
    [IsLocalRing O] [Algebra T[X] O] (P : Ideal T[X]) [P.IsPrime] (φ : Localization.AtPrime P →+* O)
    (hφ : φ.comp (algebraMap T[X] _) = algebraMap T[X] O)
    (hsh : GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsStrictHenselisation φ) (hP : P = GlobalTheory.KeyOriginCut.originIdeal T) :
    (maximalIdeal O).comap (algebraMap T[X] O) = GlobalTheory.KeyOriginCut.originIdeal T := by sorry
