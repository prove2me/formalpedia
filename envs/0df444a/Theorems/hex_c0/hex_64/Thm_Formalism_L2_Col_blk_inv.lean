-- Prove2me | Theorems.hex_c0.hex_64.Thm_Formalism_L2_Col_blk_inv
-- name    : Formalism.L2.Col.blk_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T08:20:57.24958+00:00
-- url     : https://prove2.me/theorems/c06419d2-1525-5694-ad76-90bb391bcac5
-- title:
--   Col: blk inv
-- statement:
--   The Col construction uses the blk inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLawTw.lean#L437-L442
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLawTw.lean#L437-L442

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

theorem Formalism.L2.Col.blk_inv {n : ℕ} (M M' : Matrix (Fin (n + 1)) (Fin (n + 1)) κ) (hM' : LastRowColIdentity M') (h : M' * M = 1) :
    M'.submatrix Fin.castSucc Fin.castSucc * M.submatrix Fin.castSucc Fin.castSucc = 1 := by sorry
