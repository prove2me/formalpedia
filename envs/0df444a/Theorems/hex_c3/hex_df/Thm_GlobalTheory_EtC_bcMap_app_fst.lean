-- Prove2me | Theorems.hex_c3.hex_df.Thm_GlobalTheory_EtC_bcMap_app_fst
-- name    : GlobalTheory.EtC.bcMap_app_fst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:10:13.694018+00:00
-- url     : https://prove2.me/theorems/c3dff380-609d-5a9f-9759-00e8b428fed5
-- title:
--   Et C: bc Map app fst
-- statement:
--   The Et C construction uses the bc Map app fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleEquivalenceSchemeOfStrictlyHenselianStalks.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleEquivalenceSchemeOfStrictlyHenselianStalks.lean#L23-L25

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_17.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackSchBc
import Definitions.hex_0a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBasicProperties
import Definitions.hex_77.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivOfStalkwiseBaseChangeStatement
import Definitions.hex_16.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleEquivalenceSchemeOfStrictlyHenselianStalks
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC
attribute [-instance] CategoryTheory.Limits.hasPullbackHorizPaste

theorem GlobalTheory.EtC.bcMap_app_fst {E E' : Spc} {S : Scheme.{0}} (α : E ⟶ E') (p : E' ⟶ sch.obj S) (U : Over S) :
    (bcMap α p).app U ≫ (pullback.fst p (sch.map U.hom) : (bc p).obj U ⟶ E') = pullback.fst (α ≫ p) (sch.map U.hom) ≫ α := by sorry
