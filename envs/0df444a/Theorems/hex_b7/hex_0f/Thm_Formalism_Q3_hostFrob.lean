-- Prove2me | Theorems.hex_b7.hex_0f.Thm_Formalism_Q3_hostFrob
-- name    : Formalism.Q3.hostFrob
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T10:17:49.769811+00:00
-- url     : https://prove2.me/theorems/b70f2836-361e-44a0-b04a-f6755100974a
-- title:
--   Q3: host Frob
-- statement:
--   The Q3 construction uses the host Frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CMTypeGalois/HalfTypesFromGeneral.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CMTypeGalois/HalfTypesFromGeneral.lean#L21-L21

import Definitions.hex_c7.hex_20.Def_Formalism_CMTypeGalois_CMTypeFrobenius_MQGalois
import Definitions.hex_00.hex_74.Def_Formalism_CMTypeGalois_CMTypeFrobenius_MQKummer
import Definitions.hex_af.hex_37.Def_Formalism_CMTypeGalois_CMTypeFrobenius_MQFrob
import Definitions.hex_f9.hex_40.Def_Formalism_CMTypeGalois_CMTypeFrobenius_KroneckerMeaning
import Definitions.hex_f4.hex_c2.Def_Formalism_CMTypeGalois_CMTypeFrobenius_TypesA
import Definitions.hex_21.hex_e4.Def_Formalism_CMTypeGalois_CMTypeFrobenius_TypesB
import Mathlib
import Definitions.hex_37.hex_14.Def_Formalism_CMTypeGalois_CMTypeFrobenius_HostFrob
import Definitions.hex_57.hex_5f.Def_Formalism_CMTypeGalois_CMTypeFrobenius_HostConj
import Definitions.hex_1a.hex_d3.Def_Formalism_CMTypeGalois_CMTypeFrobenius_HostInertia
import Definitions.hex_89.hex_05.Def_Formalism_CMTypeGalois_CMTypeFrobenius_HostMu
import Definitions.hex_a4.hex_ed.Def_Formalism_CMTypeGalois_CMTypeFrobenius_HostEmb
import Definitions.hex_06.hex_d5.Def_Formalism_CMTypeGalois_HalfTypesFromGeneral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Ideal
open Formalism Formalism.Q3

theorem Formalism.Q3.hostFrob : HostFrob := by sorry
