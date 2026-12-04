-- Prove2me | Theorems.hex_82.hex_66.Thm_GlobalTheory_QNormalShape_isLattice_span_basis
-- name    : GlobalTheory.QNormalShape.isLattice_span_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:22:27.556807+00:00
-- url     : https://prove2.me/theorems/8266c45c-2157-51c4-a0c4-4d31892f2af4
-- title:
--   QNormal Shape: is Lattice span basis
-- statement:
--   The QNormal Shape construction uses the is Lattice span basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsNormalFormLattice.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsNormalFormLattice.lean#L24-L27

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_52.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsNormalFormLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.QNormal
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.QNormalShape
variable {O F : Type} [CommRing O] [Field F] [Algebra O F]

theorem GlobalTheory.QNormalShape.isLattice_span_basis {N : ℕ} (b : Module.Basis (Fin N) F (Fin N → F)) :
    Submodule.IsLattice F (Submodule.span O (Set.range b)) := by sorry
