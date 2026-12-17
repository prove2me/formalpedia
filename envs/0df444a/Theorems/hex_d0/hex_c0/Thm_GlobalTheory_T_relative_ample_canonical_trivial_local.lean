-- Prove2me | Theorems.hex_d0.hex_c0.Thm_GlobalTheory_T_relative_ample_canonical_trivial_local
-- name    : GlobalTheory.T.relative_ample_canonical_trivial_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:17:42.188195+00:00
-- url     : https://prove2.me/theorems/d0c0cc5b-6a90-5534-9a0e-5e77f7242ec6
-- title:
--   T: relative ample canonical trivial local
-- statement:
--   The T construction uses the relative ample canonical trivial local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelativeAmpleCanonicalTrivialLocalStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelativeAmpleCanonicalTrivialLocalStatement.lean#L9-L10

import Mathlib
import Definitions.hex_6c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeAmpleCanonicalTrivialLocal
import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_e2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeAmpleCanonicalTrivialLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.relative_ample_canonical_trivial_local : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O] [IsNoetherianRing O] [CharZero O], IsIntegrallyClosed O → ∀ (t : SAB H (Sp O)), IsProper t.G.hom → GlobalTheory.LN.PolAt t (Out.jK O) → Out.RelAmple t.G t.PP.L ∧ Out.KTriv t.G t.PP.L := by sorry
