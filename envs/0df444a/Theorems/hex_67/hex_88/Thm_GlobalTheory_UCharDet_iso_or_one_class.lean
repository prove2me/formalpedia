-- Prove2me | Theorems.hex_67.hex_88.Thm_GlobalTheory_UCharDet_iso_or_one_class
-- name    : GlobalTheory.UCharDet.iso_or_one_class
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:57:11.471954+00:00
-- url     : https://prove2.me/theorems/6788fbb2-e285-5cb3-9965-749c86154068
-- title:
--   UChar Det: iso or one class
-- statement:
--   The UChar Det construction uses the iso or one class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealPointsUnitaryCharacterEqDetPower.lean#L79-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealPointsUnitaryCharacterEqDetPower.lean#L79-L88

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_be.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CircleHomEqZpow
import Definitions.hex_51.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CharEqOneOfDetEqOne
import Definitions.hex_91.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealIsotropicOrOneClass
import Definitions.hex_41.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPointsUnitaryCharacterEqDetPower
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UCharDet
open GlobalTheory.UTrans
open scoped ComplexOrder

theorem GlobalTheory.UCharDet.iso_or_one_class {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) (hd : H.det ≠ 0) :
    (∃ z : Fin n → ℂ, z ≠ 0 ∧ hf (starRingEnd ℂ) (H.map (starRingEnd ℂ)) z z = 0) ∨
      ∀ x y : Fin n → ℂ, hf (starRingEnd ℂ) (H.map (starRingEnd ℂ)) x x ≠ 0 →
        hf (starRingEnd ℂ) (H.map (starRingEnd ℂ)) y y ≠ 0 →
        ∃ a : ℂ, hf (starRingEnd ℂ) (H.map (starRingEnd ℂ)) y y =
          starRingEnd ℂ a * a * hf (starRingEnd ℂ) (H.map (starRingEnd ℂ)) x x := by sorry
