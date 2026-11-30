-- Prove2me | Theorems.hex_65.hex_c1.Thm_GroundTheory_Automorphic_GodementJacquet_qs_add
-- name    : GroundTheory.Automorphic.GodementJacquet.qs_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:16:56.719132+00:00
-- url     : https://prove2.me/theorems/65c141cb-9b97-56a5-9602-f78cc8e50c0d
-- title:
--   Godement Jacquet: qs add
-- statement:
--   The Godement Jacquet construction uses the qs add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalZeta.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalZeta.lean#L50-L52

import Mathlib
import Definitions.hex_db.hex_ae.Def_GroundTheory_AutomorphicForms_GL2_GJLaurentIdeal
import Definitions.hex_34.hex_fb.Def_GroundTheory_AutomorphicForms_GL2_GJZetaCore
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem GroundTheory.Automorphic.GodementJacquet.qs_add (a b : ℂ) : qs F (a + b) = qs F a * qs F b := by sorry
