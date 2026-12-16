-- Prove2me | Theorems.hex_af.hex_af.Thm_GlobalTheory_SiegPt_exists_cycAway_hom
-- name    : GlobalTheory.SiegPt.exists_cycAway_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:42:35.812067+00:00
-- url     : https://prove2.me/theorems/afaffa06-ae11-5483-9fad-8017b2846373
-- title:
--   Sieg Pt: exists cyc Away hom
-- statement:
--   The Sieg Pt construction uses the exists cyc Away hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDomainLiftPolarizedVariety.lean#L183-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDomainLiftPolarizedVariety.lean#L183-L212

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_fa.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsLevelOverIntegers
import Definitions.hex_3b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsSiegPre
import Definitions.hex_a9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsLiftPrincipallyPolarisedAbelianSquareZero
import Definitions.hex_b0.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDomainLiftPolarizedVariety
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SiegPt
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj

theorem GlobalTheory.SiegPt.exists_cycAway_hom {L : Type} [Field L] [IsAlgClosed L] (τ : L →+* ℂ) (V : ValuationSubring L) {n : ℕ}
    (hn : n ≠ 0) (hu : IsUnit (n : V)) :
    ∃ em : cycAway n →+* V, ∀ x, τ (em x) = x := by sorry
