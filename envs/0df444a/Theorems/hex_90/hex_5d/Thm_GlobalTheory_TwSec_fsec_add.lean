-- Prove2me | Theorems.hex_90.hex_5d.Thm_GlobalTheory_TwSec_fsec_add
-- name    : GlobalTheory.TwSec.fsec_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:30:53.56125+00:00
-- url     : https://prove2.me/theorems/905d6065-56d5-524e-bed6-f1667cfd583f
-- title:
--   Tw Sec: fsec add
-- statement:
--   The Tw Sec construction uses the fsec add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistSectionsLocallyGenerated.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistSectionsLocallyGenerated.lean#L103-L107

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCover
import Definitions.hex_43.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLift
import Definitions.hex_23.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistModuleFreeAndGeneratorSummand
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_00.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGenerated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.TwSec

theorem GlobalTheory.TwSec.fsec_add {q : ℕ} (i : ℤ) {U : Scheme.{0}} (f₁ f₂ : Prim q Γ(U, ⊤) →₀ ULift.{1} (ZMod q)) :
    fsec q i (f₁ + f₂) = fsec q i f₁ + fsec q i f₂ := by sorry
