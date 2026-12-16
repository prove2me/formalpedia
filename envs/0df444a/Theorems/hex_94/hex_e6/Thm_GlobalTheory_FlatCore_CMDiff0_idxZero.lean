-- Prove2me | Theorems.hex_94.hex_e6.Thm_GlobalTheory_FlatCore_CMDiff0_idxZero
-- name    : GlobalTheory.FlatCore.CMDiff0.idxZero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:28:20.835494+00:00
-- url     : https://prove2.me/theorems/94e6a682-d4e1-5bac-aa2b-30c7276f01a4
-- title:
--   CMDiff0: idx Zero
-- statement:
--   The CMDiff0 construction uses the idx Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmObjectDefiniteLieEigenLatticeDegreeDifference.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmObjectDefiniteLieEigenLatticeDegreeDifference.lean#L11-L19

import Mathlib
import Definitions.hex_f3.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmDifferentFromIdeal
import Definitions.hex_30.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmDefiniteLieIndexIdealEqNormIdealStatement
import Definitions.hex_6f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmObjectDefiniteLieEigenLatticeDegreeDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM GlobalTheory.FlatCM
noncomputable section
open GlobalTheory GlobalTheory.FlatCore GlobalTheory.FlatCore.CMDiff0

theorem GlobalTheory.FlatCore.CMDiff0.idxZero {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] (L N : Submodule (𝓞 K) V) : idx K 0 L N = ⊤ := by sorry
