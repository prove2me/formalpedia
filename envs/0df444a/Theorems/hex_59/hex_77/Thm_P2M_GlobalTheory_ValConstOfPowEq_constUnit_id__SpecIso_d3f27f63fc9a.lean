-- Prove2me | Theorems.hex_59.hex_77.Thm_P2M_GlobalTheory_ValConstOfPowEq_constUnit_id__SpecIso_d3f27f63fc9a
-- name    : P2M_GlobalTheory_ValConstOfPowEq_constUnit_id__SpecIso_d3f27f63fc9a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:21:41.337304+00:00
-- url     : https://prove2.me/theorems/597701d6-1136-54e4-83ac-651f366f612b
-- title:
--   P2 M Global Theory Val Const Of Pow Eq const Unit id  Spec Iso d3f27f63fc9a: P2 M Global Theory Val Const Of Pow Eq const Unit id  Spec Iso d3f27f63fc9a
-- statement:
--   The P2 M Global Theory Val Const Of Pow Eq const Unit id  Spec Iso d3f27f63fc9a construction uses the P2 M Global Theory Val Const Of Pow Eq const Unit id  Spec Iso d3f27f63fc9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L135-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L135-L138

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Z : Scheme.{0}} {f : Z ⟶ Spec (.of O)}

theorem P2M_GlobalTheory_ValConstOfPowEq_constUnit_id__SpecIso_d3f27f63fc9a {C : Type} [Field C] (u : Γ(Spec (.of C), ⊤)ˣ) :
    constUnit (𝟙 (Spec (.of C))) (Units.map (Scheme.ΓSpecIso (.of C)).hom.hom.toMonoidHom u) = u := by sorry

alias «GlobalTheory».«ValConstOfPowEq».«constUnit_id_ΓSpecIso» := P2M_GlobalTheory_ValConstOfPowEq_constUnit_id__SpecIso_d3f27f63fc9a
