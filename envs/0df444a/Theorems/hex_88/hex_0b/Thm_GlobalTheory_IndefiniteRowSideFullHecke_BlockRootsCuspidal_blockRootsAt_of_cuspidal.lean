-- Prove2me | Theorems.hex_88.hex_0b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockRootsCuspidal_blockRootsAt_of_cuspidal
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BlockRootsCuspidal.blockRootsAt_of_cuspidal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:34:15.0884+00:00
-- url     : https://prove2.me/theorems/880b8948-1c03-4901-8107-257a76a19325
-- title:
--   Block Roots Cuspidal: block Roots At of cuspidal
-- statement:
--   The Block Roots Cuspidal construction uses the block Roots At of cuspidal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/BlockRootsCuspidal.lean#L60-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/BlockRootsCuspidal.lean#L60-L79

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_82.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlockRootsCuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BlockRootsCuspidal

theorem GlobalTheory.IndefiniteRowSideFullHecke.BlockRootsCuspidal.blockRootsAt_of_cuspidal (D : Formalism.BasicNotions.D7) (σ : D.what₂.FT) (k : Fin 2) (v : D.nd.PlG k)
    (h : D.ntypes.cuspidal σ) : BlockRootsAt D σ k v := by sorry
