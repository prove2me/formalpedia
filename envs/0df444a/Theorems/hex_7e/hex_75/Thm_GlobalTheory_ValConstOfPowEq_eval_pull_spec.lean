-- Prove2me | Theorems.hex_7e.hex_75.Thm_GlobalTheory_ValConstOfPowEq_eval_pull_spec
-- name    : GlobalTheory.ValConstOfPowEq.eval_pull_spec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:24:19.964198+00:00
-- url     : https://prove2.me/theorems/7e757046-ef23-5fb6-af63-4d37d1379aed
-- title:
--   Val Const Of Pow Eq: eval pull spec
-- statement:
--   The Val Const Of Pow Eq construction uses the eval pull spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L196-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L196-L204

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ValConstOfPowEq
noncomputable section

theorem GlobalTheory.ValConstOfPowEq.eval_pull_spec {R C : Type} [CommRing R] [Field C] [Algebra R C]
    (k : ⊤ ≤ Spec.map (CommRingCat.ofHom (algebraMap R C)) ⁻¹ᵁ ⊤) (a : Γ(Spec (.of R), ⊤)ˣ) :
    (Scheme.ΓSpecIso (.of C)).hom.hom
      ((res k (pullU (Spec.map (CommRingCat.ofHom (algebraMap R C))) ⊤ a) : Γ(Spec (.of C), ⊤)ˣ) :
        Γ(Spec (.of C), ⊤)) = algebraMap R C ((Scheme.ΓSpecIso (.of R)).hom.hom a.val) := by sorry
