-- Prove2me | Theorems.hex_c2.hex_25.Thm_GlobalTheory_FlagZ_mem_range_orbit_of_specializes
-- name    : GlobalTheory.FlagZ.mem_range_orbit_of_specializes
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T18:53:57.879138+00:00
-- url     : https://prove2.me/theorems/c225bfd9-a673-52f9-b350-a90cde4f0f95
-- title:
--   Flag Z: mem range orbit of specializes
-- statement:
--   The Flag Z construction uses the mem range orbit of specializes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagOrbitMapSurjective.lean#L33-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagOrbitMapSurjective.lean#L33-L54

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_05.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfValILeOne
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOrbitMapSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open IsLocalRing
open GlobalTheory GlobalTheory.FlagZ
variable {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι) (l : κ → Fin (N + 1))

theorem GlobalTheory.FlagZ.mem_range_orbit_of_specializes (x' : Sp (GLRing ι N)) (y : Part a l) (h : orbit a l x' ⤳ y) :
    y ∈ Set.range (orbit a l) := by sorry
