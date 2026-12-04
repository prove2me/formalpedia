-- Prove2me | Theorems.hex_63.hex_4e.Thm_P2M_GlobalTheory_CharValCompare_rhoJ__eq_c0823d2fb782
-- name    : P2M_GlobalTheory_CharValCompare_rhoJ__eq_c0823d2fb782
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:52:57.807941+00:00
-- url     : https://prove2.me/theorems/634eb4d6-2a3f-4d6c-8a62-b221cccc7887
-- title:
--   P2 M Global Theory Char Val Compare rho J  eq c0823d2fb782: P2 M Global Theory Char Val Compare rho J  eq c0823d2fb782
-- statement:
--   The P2 M Global Theory Char Val Compare rho J  eq c0823d2fb782 construction uses the P2 M Global Theory Char Val Compare rho J  eq c0823d2fb782 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormOneDetIdealTransportedLattice.lean#L293-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormOneDetIdealTransportedLattice.lean#L293-L297

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7} {Z : Dat} {s : Seam D Z.X} {χ : TaylorLogMetric.IdE D → ℂ}
  {sel : HeightOneSpectrum (𝓞 Z.X.F) → HeightOneSpectrum (𝓞 Z.X.E)} {S : Set ℕ}
  {mu : Tup Z.X.F Z.X.E Z.X.K S} {cst : LocCst Z.X (rowSG Z.Pr sel mu)}

theorem P2M_GlobalTheory_CharValCompare_rhoJ__eq_c0823d2fb782 (hs : s.Ok) (hK : CharacterValuation.ChiInK s χ) (i : ℕ) {n : ℕ} {N : Submodule (𝓞 Z.X.E) (Sp Z.X.E n)} (hN : IsSdLat N)
    (fr : Frs Z.X.E n (rowSG Z.Pr sel mu)) :
    ScalarCharacterTwist.rhoJ' s χ sel mu cst i N fr = s.σ₀ (CharacterValuation.rho' Z s χ sel mu cst i N fr) := by sorry

alias «GlobalTheory».«CharValCompare».«rhoJ'_eq» := P2M_GlobalTheory_CharValCompare_rhoJ__eq_c0823d2fb782
