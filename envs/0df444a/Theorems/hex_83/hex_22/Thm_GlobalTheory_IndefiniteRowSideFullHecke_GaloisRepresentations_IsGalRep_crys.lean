-- Prove2me | Theorems.hex_83.hex_22.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaloisRepresentations_IsGalRep_crys
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.GaloisRepresentations.IsGalRep.crys
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:34:45.310945+00:00
-- url     : https://prove2.me/theorems/83221e1f-7fe3-4325-95fa-4a9c15dfcc21
-- title:
--   Is Gal Rep: crys
-- statement:
--   The Is Gal Rep construction uses the crys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/GaloisRepresentations.lean#L76-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/GaloisRepresentations.lean#L76-L80

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_9e.hex_38.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_GaloisRepresentations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GaloisRepresentations
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem GlobalTheory.IndefiniteRowSideFullHecke.GaloisRepresentations.IsGalRep.crys {i : N.Loc} {a : ℕ} {π : A.CG a} {r : Rep N i a} (h : IsGalRep N A i π r)
    (w : PlE H) (hw : w ∈ placesOver H.E (N.l i)) (hu : A.unr (A.locG π w)) : A.IsCrysW i r w := by sorry
