-- Prove2me | Theorems.hex_6f.hex_3f.Thm_Formalism_L2_Col_blk_D
-- name    : Formalism.L2.Col.blk_D
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T08:20:34.434016+00:00
-- url     : https://prove2.me/theorems/6f3f7f3b-79c0-5741-8d2e-fe44a9730c7d
-- title:
--   Col: blk D
-- statement:
--   The Col construction uses the blk D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLawTw.lean#L444-L465
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLawTw.lean#L444-L465

import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Definitions.hex_1a.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTopLawTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {κ : Type} [CommRing κ]

theorem Formalism.L2.Col.blk_D {n r d : ℕ} (hn : n = r + d) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) κ) (hM : LastRowColIdentity M) :
    (M.submatrix (brI (show n + 1 = r + (d + 1) by omega)) (brI (show n + 1 = r + (d + 1) by omega))).det =
      ((M.submatrix Fin.castSucc Fin.castSucc).submatrix (brI hn) (brI hn)).det := by sorry
