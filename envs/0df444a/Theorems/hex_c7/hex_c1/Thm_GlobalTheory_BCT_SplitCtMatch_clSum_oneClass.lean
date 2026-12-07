-- Prove2me | Theorems.hex_c7.hex_c1.Thm_GlobalTheory_BCT_SplitCtMatch_clSum_oneClass
-- name    : GlobalTheory.BCT.SplitCtMatch.clSum_oneClass
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:52:41.468928+00:00
-- url     : https://prove2.me/theorems/c7c1e6bf-df90-5869-9bf7-62a362e191c3
-- title:
--   Split Ct Match: cl Sum one Class
-- statement:
--   The Split Ct Match construction uses the cl Sum one Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceTwistedConstantTermMatches.lean#L58-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceTwistedConstantTermMatches.lean#L58-L82

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralLeviConstantTermStatement
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
import Definitions.hex_c9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalIntegralIntegralNormCongruen
import Definitions.hex_c4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjGLOfCharpolyEqOfSeparable
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceTwistedConstantTermMatches
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.SplitCtMatch

theorem GlobalTheory.BCT.SplitCtMatch.clSum_oneClass : ∀ {G : Type} [Group G] [TopologicalSpace G] (θ : G →* G) (K : Subgroup G) (S : Set G)
    (wt f : G → ℂ) (δ : G), δ ∈ S → (∀ y ∈ S, ∃ g, y = g⁻¹ * δ * θ g) → (∀ g, g⁻¹ * δ * θ g ∈ S) →
    (∀ g, wt (g⁻¹ * δ * θ g) = wt δ) → (∀ g, twOrb θ K (g⁻¹ * δ * θ g) f = twOrb θ K δ f) →
    clSum θ K S wt f = wt δ * twOrb θ K δ f := by sorry
