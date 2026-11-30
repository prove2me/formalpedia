-- Prove2me | Theorems.hex_c1.hex_4f.Thm_GlobalTheory_HubLoc_image_mem_Kur
-- name    : GlobalTheory.HubLoc.image_mem_Kur
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:45:21.599052+00:00
-- url     : https://prove2.me/theorems/c14fd237-eb0e-539e-afdd-6886434d30bf
-- title:
--   Hub Loc: image mem Kur
-- statement:
--   The Hub Loc construction uses the image mem Kur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/FinrankMaxUnramifiedSubfieldPadicFinExtPos.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/FinrankMaxUnramifiedSubfieldPadicFinExtPos.lean#L123-L125

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3f.hex_68.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_CycImage
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HubLoc
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions.Loc
open Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime] {R : Ranks} (H : Host R) (J : H.E →+* Om l)

theorem GlobalTheory.HubLoc.image_mem_Kur (hlN : ¬ l ∣ H.condN) (x : H.E) : J x ∈ MaximalUnramifiedExtension l := by sorry
