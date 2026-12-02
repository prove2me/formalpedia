-- Prove2me | Theorems.hex_84.hex_2c.Thm_P2M_CrystallineSemistableComparison_RootOfUnityLemmas_cast_zero__7b1437d93e62
-- name    : P2M_CrystallineSemistableComparison_RootOfUnityLemmas_cast_zero__7b1437d93e62
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:40:15.804031+00:00
-- url     : https://prove2.me/theorems/842c1599-c9f8-5152-9f86-7f603b9382c9
-- title:
--   P2 M Crystalline Semistable Comparison Root Of Unity Lemmas cast zero  7b1437d93e62: P2 M Crystalline Semistable Comparison Root Of Unity Lemmas cast zero  7b1437d93e62
-- statement:
--   The P2 M Crystalline Semistable Comparison Root Of Unity Lemmas cast zero  7b1437d93e62 construction uses the P2 M Crystalline Semistable Comparison Root Of Unity Lemmas cast zero  7b1437d93e62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/EqZeroOfCast.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/EqZeroOfCast.lean#L22-L24

import Mathlib
import Definitions.hex_a2.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtProps
import Definitions.hex_7b.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_SecMapZero
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_ee.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_EqZeroOfCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open CrystallineSemistableComparison
open GlobalTheory.EtC
open CrystallineSemistableComparison.RootOfUnityLemmas

theorem P2M_CrystallineSemistableComparison_RootOfUnityLemmas_cast_zero__7b1437d93e62 {q : ℕ} {E : Spc} {n i n' i' : ℤ} (hn : n = n') (hi : i = i') :
    (0 : Ht q E n i).cast hn hi = 0 := by sorry

alias «CrystallineSemistableComparison».«RootOfUnityLemmas».«cast_zero'» := P2M_CrystallineSemistableComparison_RootOfUnityLemmas_cast_zero__7b1437d93e62
