-- Prove2me | Theorems.hex_68.hex_15.Thm_P2M_Formalism_MainNotions_N_K_Norm_map_smul_toK__1b85c6fe9a8b
-- name    : P2M_Formalism_MainNotions_N_K_Norm_map_smul_toK__1b85c6fe9a8b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:06:04.710836+00:00
-- url     : https://prove2.me/theorems/6815b54d-1e03-5e2d-8c43-a7315ed7d184
-- title:
--   P2 M Formalism Main Notions N K Norm map smul to K  1b85c6fe9a8b: P2 M Formalism Main Notions N K Norm map smul to K  1b85c6fe9a8b
-- statement:
--   The P2 M Formalism Main Notions N K Norm map smul to K  1b85c6fe9a8b construction uses the P2 M Formalism Main Notions N K Norm map smul to K  1b85c6fe9a8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/TheoremN5OfNormalizedItems.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/TheoremN5OfNormalizedItems.lean#L59-L62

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

theorem P2M_Formalism_MainNotions_N_K_Norm_map_smul_toK__1b85c6fe9a8b (c : D.nd.O i) (A : MatN D.nd i) :
    (c • A).map (toK D.nd i) = toK D.nd i c • A.map (toK D.nd i) := by sorry

alias «Formalism».«MainNotions».«N».«K».«Norm».«map_smul_toK'» := P2M_Formalism_MainNotions_N_K_Norm_map_smul_toK__1b85c6fe9a8b
