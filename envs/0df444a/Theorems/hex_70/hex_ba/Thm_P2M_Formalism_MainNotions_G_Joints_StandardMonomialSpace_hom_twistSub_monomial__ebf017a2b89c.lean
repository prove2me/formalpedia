-- Prove2me | Theorems.hex_70.hex_ba.Thm_P2M_Formalism_MainNotions_G_Joints_StandardMonomialSpace_hom_twistSub_monomial__ebf017a2b89c
-- name    : P2M_Formalism_MainNotions_G_Joints_StandardMonomialSpace_hom_twistSub_monomial__ebf017a2b89c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:03:04.569074+00:00
-- url     : https://prove2.me/theorems/70ba2ca6-922d-51cb-a72b-15d10325b65d
-- title:
--   P2 M Formalism Main Notions G Joints Standard Monomial Space hom twist Sub monomial  ebf017a2b89c: P2 M Formalism Main Notions G Joints Standard Monomial Space hom twist Sub monomial  ebf017a2b89c
-- statement:
--   The P2 M Formalism Main Notions G Joints Standard Monomial Space hom twist Sub monomial  ebf017a2b89c construction uses the P2 M Formalism Main Notions G Joints Standard Monomial Space hom twist Sub monomial  ebf017a2b89c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L591-L602
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L591-L602

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G

theorem P2M_Formalism_MainNotions_G_Joints_StandardMonomialSpace_hom_twistSub_monomial__ebf017a2b89c {R : Type} [CommRing R] {ι : Type} {n : ℕ} (LL : Letters ι) (S : Set ι) (j : Fin n)
    (m : ι × Fin n →₀ ℕ) (a : R) :
    twistSub LL S j (monomial m a) ∈ Pol (GLLaurent R n) n (fun i => multideg m i) := by sorry

alias «Formalism».«MainNotions».«G».«Joints».«StandardMonomialSpace».«hom_twistSub_monomial'» := P2M_Formalism_MainNotions_G_Joints_StandardMonomialSpace_hom_twistSub_monomial__ebf017a2b89c
