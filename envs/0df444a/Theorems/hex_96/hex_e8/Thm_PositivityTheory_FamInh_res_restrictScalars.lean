-- Prove2me | Theorems.hex_96.hex_e8.Thm_PositivityTheory_FamInh_res_restrictScalars
-- name    : PositivityTheory.FamInh.res_restrictScalars
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:27:06.635333+00:00
-- url     : https://prove2.me/theorems/96e8144f-2def-4b4b-b96f-f3f491cd5af4
-- title:
--   Fam Inh: res restrict Scalars
-- statement:
--   The Fam Inh construction uses the res restrict Scalars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlaceConnectedComponents/ArtinA.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlaceConnectedComponents/ArtinA.lean#L57-L60

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_b1.hex_77.Def_Development_WeilBound_CoreStatements_PlaceConnectedComponents_ArtinA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped Pointwise
open PositivityTheory PositivityTheory.FamInh
variable {K L Ω : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field Ω] [Algebra K L] [Algebra L Ω]
  [Algebra K Ω] [IsScalarTower K L Ω] [IsAlgClosure K Ω] [IsAlgClosure L Ω]
variable [IsGalois K L]
omit [NumberField K] [NumberField L] [IsAlgClosure K Ω] [IsAlgClosure L Ω]

theorem PositivityTheory.FamInh.res_restrictScalars (g : Ω ≃ₐ[L] Ω) : AlgEquiv.restrictNormalHom L (g.restrictScalars K : G K Ω) = 1 := by sorry
