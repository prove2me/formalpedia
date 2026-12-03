-- Prove2me | Theorems.hex_8f.hex_cd.Thm_Formalism_L2_Host_DtTied_muTil_rat
-- name    : Formalism.L2.Host.DtTied.muTil_rat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:29:31.50516+00:00
-- url     : https://prove2.me/theorems/8fcd7aab-1469-5bb3-bcf5-e12dd144b552
-- title:
--   Dt Tied: mu Til rat
-- statement:
--   The Dt Tied construction uses the mu Til rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharRat.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharRat.lean#L58-L62

import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem Formalism.L2.Host.DtTied.muTil_rat {D : D7} {C : CharFrame D} (T : DtTied D C) (j : Fin D.R.m) :
    letI := D.host.cmStar
    ∀ (k : D.host.Eˣ) (z : unitary D.host.E), (z : D.host.E) * D.host.conj (k : D.host.E) = k →
      D.muTil (j.1 + 1) (D.e1Dt z) = ((C.mu0 j).inf k)⁻¹ := by sorry
