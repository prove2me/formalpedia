-- Prove2me | Theorems.hex_4b.hex_43.Thm_Formalism_L2_Pj_LocFldPf_isPrecomplete
-- name    : Formalism.L2.Pj.LocFldPf.isPrecomplete
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:35:46.699008+00:00
-- url     : https://prove2.me/theorems/4b43661b-b2fe-45e7-bcd0-5c5c49057075
-- title:
--   Loc Fld Pf: is Precomplete
-- statement:
--   The Loc Fld Pf construction uses the is Precomplete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LocFld.lean#L58-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LocFld.lean#L58-L106

import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Definitions.hex_1f.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFld
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open IsDedekindDomain NumberField HeightOneSpectrum Filter
open scoped WithZero Topology
open Formalism.L2.Pj.LocFldPf
variable {R : Type} [CommRing R] [IsDedekindDomain R] {L : Type} [Field L] [Algebra R L]
  [IsFractionRing R L] (w : HeightOneSpectrum R)
local notation "Lw" => adicCompletion L w
local notation "Ow" => adicCompletionIntegers L w

theorem Formalism.L2.Pj.LocFldPf.isPrecomplete : IsPrecomplete (IsLocalRing.maximalIdeal Ow) Ow := by sorry
