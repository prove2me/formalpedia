-- Prove2me | Theorems.hex_63.hex_70.Thm_GlobalTheory_CuspRep_LocSph_gl_ext
-- name    : GlobalTheory.CuspRep.LocSph.gl_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:12:17.044037+00:00
-- url     : https://prove2.me/theorems/63709cfd-81aa-5bdb-bfb8-a6264d30668d
-- title:
--   Loc Sph: gl ext
-- statement:
--   The Loc Sph construction uses the gl ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFixedOfMemISup.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFixedOfMemISup.lean#L50-L53

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_42.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFixedOfMemISup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep Topology Matrix Filter
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.LocSph
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.CuspRep.LocSph.gl_ext {x y : GL (Fin a) (Af E)}
    (h : ∀ v, GeneralLinearGroup.map (pLoc E v) x = GeneralLinearGroup.map (pLoc E v) y) : x = y := by sorry
