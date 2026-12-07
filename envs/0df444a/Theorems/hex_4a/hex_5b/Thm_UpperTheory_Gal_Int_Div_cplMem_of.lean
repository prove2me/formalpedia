-- Prove2me | Theorems.hex_4a.hex_5b.Thm_UpperTheory_Gal_Int_Div_cplMem_of
-- name    : UpperTheory.Gal.Int.Div.cplMem_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:55:37.366362+00:00
-- url     : https://prove2.me/theorems/4a5bef3b-dfed-5a72-9bcf-1ac33ff916f7
-- title:
--   Div: cpl Mem of
-- statement:
--   The Div construction uses the cpl Mem of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/ZetaCharacterDivisibility/PCplMem.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/ZetaCharacterDivisibility/PCplMem.lean#L8-L11

import Mathlib
import Definitions.hex_03.hex_59.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_ZetaCharacterDivisibility_StConj
import Definitions.hex_8f.hex_70.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_ZetaCharacterDivisibility_PCplMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Div

theorem UpperTheory.Gal.Int.Div.cplMem_of : CplMem := by sorry
