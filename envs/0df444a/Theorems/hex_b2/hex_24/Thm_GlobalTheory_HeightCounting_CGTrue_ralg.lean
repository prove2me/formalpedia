-- Prove2me | Theorems.hex_b2.hex_24.Thm_GlobalTheory_HeightCounting_CGTrue_ralg
-- name    : GlobalTheory.HeightCounting.CGTrue.ralg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:16:19.602917+00:00
-- url     : https://prove2.me/theorems/b224a4d9-931b-5efa-bc72-75e4db750900
-- title:
--   CGTrue: ralg
-- statement:
--   The CGTrue construction uses the ralg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/Nontrivial.lean#L67-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/Nontrivial.lean#L67-L68

import Mathlib
import Definitions.hex_c2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CGTrue
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_ea.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Nontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.L2.Host GlobalTheory.CuspRep NumberField IsDedekindDomain

theorem GlobalTheory.HeightCounting.CGTrue.ralg {hL D T} (C : CGTrue hL D T) a (π : D.naut.CG a) : haveI := host_isCMField D.host; D.naut.ralg π ↔ (C.e a π).IsRegAlg := by sorry
