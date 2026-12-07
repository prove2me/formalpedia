-- Prove2me | Theorems.hex_b9.hex_a1.Thm_GlobalTheory_LocIdealAdele_valued_le
-- name    : GlobalTheory.LocIdealAdele.valued_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:41:11.792357+00:00
-- url     : https://prove2.me/theorems/b9a1224b-01a1-51fd-a943-9df52b682399
-- title:
--   Loc Ideal Adele: valued le
-- statement:
--   The Loc Ideal Adele construction uses the valued le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdeleBaseChangeMemIdeal.lean#L31-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdeleBaseChangeMemIdeal.lean#L31-L55

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_68.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLogHomIsMultipleOfLogAbs
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_5b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleBaseChangeMemIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped nonZeroDivisors TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LocIdealAdele
open GroundTheory.Global GroundTheory.Global.AdeleBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LocIdealAdele.valued_le {𝔞 : FractionalIdeal (𝓞 E)⁰ E} (h𝔞 : 𝔞 ≠ 0) (w : HeightOneSpectrum (𝓞 E))
    {y : Fv F (below F w) ⊗[F] E} (hy : y ∈ GlobalTheory.LocIdeal.locId (below F w) 𝔞) :
    Valued.v (SemiLocal.tensorMap E (below F w) y ⟨w, liesOver_below w⟩) ≤
      WithZero.exp (-FractionalIdeal.count E w 𝔞) := by sorry
