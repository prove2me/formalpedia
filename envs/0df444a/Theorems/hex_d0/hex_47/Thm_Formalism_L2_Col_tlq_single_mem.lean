-- Prove2me | Theorems.hex_d0.hex_47.Thm_Formalism_L2_Col_tlq_single_mem
-- name    : Formalism.L2.Col.tlq_single_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T08:20:19.332889+00:00
-- url     : https://prove2.me/theorems/d047467a-0b4f-5927-9d24-44e8b021e2ad
-- title:
--   Col: tlq single mem
-- statement:
--   The Col construction uses the tlq single mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLawTw.lean#L385-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLawTw.lean#L385-L393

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
open Classical
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))

theorem Formalism.L2.Col.tlq_single_mem {n : ℕ} (e : ℕ → ℤ) (j : Fin n) (hj : e j.1 = 0) : (Pi.single j 1 : Sp E n) ∈ LocE.sclLat P (qOf P) n e := by sorry
