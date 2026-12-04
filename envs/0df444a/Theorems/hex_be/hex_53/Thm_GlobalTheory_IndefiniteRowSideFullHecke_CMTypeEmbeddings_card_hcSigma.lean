-- Prove2me | Theorems.hex_be.hex_53.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CMTypeEmbeddings_card_hcSigma
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings.card_hcSigma
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:50:14.2969+00:00
-- url     : https://prove2.me/theorems/be53bc3e-7519-5be9-971e-278879b4f0ac
-- title:
--   CMType Embeddings: card hc Sigma
-- statement:
--   The CMType Embeddings construction uses the card hc Sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/CMTypeEmbeddings.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/CMTypeEmbeddings.lean#L32-L36

import Mathlib
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdOfMono0L
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CMTypeEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.L2.Host NumberField IsDedekindDomain

theorem GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings.card_hcSigma {R : Ranks} (P : HCParam R) : Multiset.card (hcSigma P) = R.r := by sorry
