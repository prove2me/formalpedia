-- Prove2me | Theorems.hex_73.hex_ce.Thm_GlobalTheory_EqCovol_IsoPlane_selfD_of_isSelfDualTr
-- name    : GlobalTheory.EqCovol.IsoPlane.selfD_of_isSelfDualTr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:53:51.917625+00:00
-- url     : https://prove2.me/theorems/73ce0703-217b-5053-a2c9-36c29c44fc76
-- title:
--   Iso Plane: self D of is Self Dual Tr
-- statement:
--   The Iso Plane construction uses the self D of is Self Dual Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicIndefiniteSelfDualTraceForm.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicIndefiniteSelfDualTraceForm.lean#L20-L31

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualTr
import Definitions.hex_75.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LinearIndependentSingleAdd
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_b2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsAdelicMatrix
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_7f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsCongrIffTraceFormsIsometricCm
import Definitions.hex_7b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicIndefiniteSelfDualTraceForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped nonZeroDivisors Matrix
noncomputable section
open GlobalTheory GlobalTheory.EqCovol GlobalTheory.EqCovol.IsoPlane
open GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.EqCovol.IsoPlane.selfD_of_isSelfDualTr {r : ℕ} (Y : Data E r) (h : IsSelfDualTr Y) : GlobalTheory.SW.SelfD Y Y.Λ := by sorry
