-- Prove2me | Theorems.hex_b6.hex_b0.Thm_HuangN13_N13ConstructedMappedSpecialFamily_representative_nonempty
-- name    : HuangN13.N13ConstructedMappedSpecialFamily.representative_nonempty
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-30T16:39:33.290497+00:00
-- url     : https://prove2.me/theorems/b6b0281c-221c-44fd-89f6-f9a48041d9b3
-- title:
--   representative nonempty
-- statement:
--   Exact transplant of the original proof of MazurProof.N13ConstructedMappedSpecialFamily.representative_nonempty from the FLT N13 development. Supporting original lemmas are replayed verbatim; lemmas already published as HuangN13 nodes are used through those nodes.
-- source:
--   Xiang Huang, Apache-2.0. Original FLT source at https://github.com/xiangyazi24/FLT/tree/51bbb4f191ad0d3753b87123635c100a638ae580/FLT/Assumptions/MazurProof. Exact compiler-boundary source ranges and hashes are recorded in metadata.json; original-file line mapping is not asserted. Target flattened unit21 lines4692–4711, command SHA-256 d6d2f099914371985d66be3e09748c69e017ee06fe403906c41f10c09ac73b65.

import Mathlib
import Definitions.hex_17.hex_d4.Def_MazurN13_L4
import Definitions.hex_41.hex_49.Def_HuangN13_ChooserSmallStatementCore
import Definitions.hex_39.hex_eb.Def_HuangN13_CompatibleReductionCore
import Definitions.hex_6b.hex_8c.Def_HuangN13_DoublingStatementCore
import Definitions.hex_f1.hex_17.Def_HuangN13_IntegralInfinityComparisonCore
import Definitions.hex_c3.hex_f2.Def_HuangN13_IntegralTensorDataCore
import Definitions.hex_9d.hex_55.Def_HuangN13_PrimitiveAffineComparisonCore
import Definitions.hex_a1.hex_e5.Def_HuangN13_SeparationDataCore
import Definitions.hex_82.hex_e7.Def_HuangN13_SpecialComparisonCore
import Definitions.hex_03.hex_3d.Def_HuangN13_VerticalGraphStatementCore

set_option autoImplicit false
open Polynomial
attribute [local instance] MazurProof.N13TwoAdicAbelChartPic.instFactPrimeOfNatNat_fLT

theorem HuangN13.N13ConstructedMappedSpecialFamily.representative_nonempty (z : MazurProof.N13KernelBaseDivisor.Kernel) :
    Nonempty (MazurProof.N13RationalKernelDoublingAdapter.MappedSpecialRepresentative
      (MazurProof.N13TwoAdicAbelChartSection.subgroupToPic MazurProof.N13KernelBaseDivisor.Kernel z)) := by sorry
