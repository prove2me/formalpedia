-- Prove2me | Theorems.hex_9a.hex_85.Thm_P2M_GlobalTheory_BCT_SplitCtMatch_twOrb_transport__ed54f09651e8
-- name    : P2M_GlobalTheory_BCT_SplitCtMatch_twOrb_transport__ed54f09651e8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:52:35.871635+00:00
-- url     : https://prove2.me/theorems/9a8509fd-d023-576b-8e4e-2c774a9626bd
-- title:
--   P2 M Global Theory BCT Split Ct Match tw Orb transport  ed54f09651e8: P2 M Global Theory BCT Split Ct Match tw Orb transport  ed54f09651e8
-- statement:
--   The P2 M Global Theory BCT Split Ct Match tw Orb transport  ed54f09651e8 construction uses the P2 M Global Theory BCT Split Ct Match tw Orb transport  ed54f09651e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceTwistedConstantTermMatches.lean#L181-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceTwistedConstantTermMatches.lean#L181-L191

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralLeviConstantTermStatement
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
import Definitions.hex_c9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalIntegralIntegralNormCongruen
import Definitions.hex_c4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjGLOfCharpolyEqOfSeparable
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceTwistedConstantTermMatches
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
open GlobalTheory.TwOrbConj
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

theorem P2M_GlobalTheory_BCT_SplitCtMatch_twOrb_transport__ed54f09651e8 [IsTopologicalGroup G] [IsTopologicalGroup H] (e : G ≃ₜ* H) (θ : G →* G) (θ' : H →* H)
    (K : Subgroup G) (K' : Subgroup H) (δ : G) (f : G → ℂ) (f' : H → ℂ) (he : ∀ g, e (θ g) = θ' (e g))
    (hK : ∀ g, g ∈ K ↔ e g ∈ K') (hf : ∀ g, f' (e g) = f g) : twOrb θ K δ f = twOrb θ' K' (e δ) f' := by sorry

alias «GlobalTheory».«BCT».«SplitCtMatch».«twOrb_transport'» := P2M_GlobalTheory_BCT_SplitCtMatch_twOrb_transport__ed54f09651e8
