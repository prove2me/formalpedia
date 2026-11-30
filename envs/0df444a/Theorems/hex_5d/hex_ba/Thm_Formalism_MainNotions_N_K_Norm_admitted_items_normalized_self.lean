-- Prove2me | Theorems.hex_5d.hex_ba.Thm_Formalism_MainNotions_N_K_Norm_admitted_items_normalized_self
-- name    : Formalism.MainNotions.N.K.Norm.admitted_items_normalized_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:05:17.305157+00:00
-- url     : https://prove2.me/theorems/5dba60c4-5783-5447-a8ac-0a71ebe9717c
-- title:
--   Norm: admitted items normalized self
-- statement:
--   The Norm construction uses the admitted items normalized self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/TheoremN5OfNormalizedItems.lean#L103-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/TheoremN5OfNormalizedItems.lean#L103-L104

import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Definitions.hex_f7.hex_14.Def_Formalism_AdmissibleDesigns_TheoremN5OfNormalizedItems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions.N Topology
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)

theorem Formalism.MainNotions.N.K.Norm.admitted_items_normalized_self (hA : AdmR i r ρ π) : AdmR i (rN i r ρ π) ρ π := by sorry
