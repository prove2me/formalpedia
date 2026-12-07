-- Prove2me | Theorems.hex_60.hex_55.Thm_GlobalTheory_VacLine_pure_mkPt
-- name    : GlobalTheory.VacLine.pure_mkPt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:25:38.593786+00:00
-- url     : https://prove2.me/theorems/60554116-cc45-59d4-9c8f-07ced7b8d219
-- title:
--   Vac Line: pure mk Pt
-- statement:
--   The Vac Line construction uses the pure mk Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvFinMkPt.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvFinMkPt.lean#L41-L44

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.VacLine
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.VacLine.pure_mkPt {κ : Type} [Fintype κ] (f : SInf F κ) (φ : ∀ v : Pl F, (κ → Fv F v) → ℂ)
    (x : κ → mixedEmbedding.mixedSpace F) (y : κ → Af F) : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ (mkPt x y) = f x * vacProd φ y := by sorry
