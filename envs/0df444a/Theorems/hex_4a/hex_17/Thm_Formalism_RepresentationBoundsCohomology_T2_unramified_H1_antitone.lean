-- Prove2me | Theorems.hex_4a.hex_17.Thm_Formalism_RepresentationBoundsCohomology_T2_unramified_H1_antitone
-- name    : Formalism.RepresentationBoundsCohomology.T2.unramified_H1_antitone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:16:20.406474+00:00
-- url     : https://prove2.me/theorems/4a17ed11-f3e5-4516-bf00-052ca2ce695b
-- title:
--   T2: unramified H1 antitone
-- statement:
--   The T2 construction uses the unramified H1 antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CupProductVanishing/CupProductProofs/CoboundaryTrivialActionZero.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CupProductVanishing/CupProductProofs/CoboundaryTrivialActionZero.lean#L40-L47

import Definitions.hex_a1.hex_53.Def_Formalism_WachLatticeTwists_CupProductVanishing_StatVhEInChi
import Definitions.hex_9f.hex_cf.Def_Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_CoboundaryTrivialActionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism.NG
open Formalism.RepresentationBoundsCohomology.BR
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.T2

theorem Formalism.RepresentationBoundsCohomology.T2.unramified_H1_antitone {O : Type*} [CommRing O] {Γ : Type*} [Group Γ] {M : Type*} [AddCommGroup M] [Module O M]
    (ρ : Representation O Γ M) (h : ∀ g m, ρ g m = m) {I J : Subgroup Γ} (hIJ : I ≤ J) : unrH1 ρ J ≤ unrH1 ρ I := by sorry
