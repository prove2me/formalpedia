-- Prove2me | Theorems.hex_ac.hex_82.Thm_GlobalTheory_TwFin_prod
-- name    : GlobalTheory.TwFin.prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:44:21.170567+00:00
-- url     : https://prove2.me/theorems/ac82f1f1-69fd-5d8c-a9be-f7cdae9382f8
-- title:
--   Tw Fin: prod
-- statement:
--   The Tw Fin construction uses the prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerDecomposition.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerDecomposition.lean#L11-L25

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwFin
import Definitions.hex_c4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFinitenessGl1UnramifiedStatement
import Definitions.hex_07.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFinitenessSeparableNormStatement
import Definitions.hex_cd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerDecomposition
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.TwFin

theorem GlobalTheory.TwFin.prod {H₁ H₂ : Type} [Group H₁] [Group H₂] (θ₁ : H₁ →* H₁) (θ₂ : H₂ →* H₂) (K₁ : Subgroup H₁)
    (K₂ : Subgroup H₂) (δ₁ N₁ : H₁) (δ₂ N₂ : H₂) (h₁ : TwFin θ₁ K₁ δ₁ N₁) (h₂ : TwFin θ₂ K₂ δ₂ N₂) :
    TwFin (θ₁.prodMap θ₂) (K₁.prod K₂) (δ₁, δ₂) (N₁, N₂) := by sorry
