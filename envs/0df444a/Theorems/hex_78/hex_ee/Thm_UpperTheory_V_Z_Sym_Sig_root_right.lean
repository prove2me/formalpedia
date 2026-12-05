-- Prove2me | Theorems.hex_78.hex_ee.Thm_UpperTheory_V_Z_Sym_Sig_root_right
-- name    : UpperTheory.V.Z.Sym.Sig.root_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T22:48:35.281959+00:00
-- url     : https://prove2.me/theorems/78eef7cd-c85a-597c-9997-af6e975f2893
-- title:
--   Sig: root right
-- statement:
--   The Sig construction uses the root right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/SignatureIntegrality/QuaternionDoubleCosetIndicator.lean#L38-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/SignatureIntegrality/QuaternionDoubleCosetIndicator.lean#L38-L38

import Definitions.hex_55.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_UnitaryHyperbolicOrbitCount
import Definitions.hex_d3.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_LevelTwoFiniteIndex
import Definitions.hex_79.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_QuaternionDoubleCosetIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix Polynomial GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Sig
open Classical Loc Glob
variable {K : Type} [Field K] {Δ s : K}

theorem UpperTheory.V.Z.Sym.Sig.root_right (a : Kˣ) : ((a⁻¹ : Kˣ) : K) * (a⁻¹ : Kˣ) = ((a : K) + (a⁻¹ : Kˣ)) * (a⁻¹ : Kˣ) - 1 := by sorry
