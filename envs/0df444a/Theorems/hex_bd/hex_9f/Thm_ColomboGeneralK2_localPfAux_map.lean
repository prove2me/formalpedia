-- Prove2me | Theorems.hex_bd.hex_9f.Thm_ColomboGeneralK2_localPfAux_map
-- name    : ColomboGeneralK2.localPfAux_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:03.684327+00:00
-- url     : https://prove2.me/theorems/bd9faa9c-17eb-531a-833b-44b24e8b6221
-- title:
--   Colombo General K2: local Pf Aux map
-- statement:
--   `localPfAux` is invariant under simultaneous reindexing of the matrix and
--   its explicit row list.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/PfAgreement.lean#L62-L81
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/PfAgreement.lean#L62-L81

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.List.FinRange
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
set_option autoImplicit true
open ColomboGeneralK2
variable {R I J : Type*} [CommRing R]

theorem ColomboGeneralK2.localPfAux_map (A : I → I → R) (f : J → I) (fuel : Nat) (js : List J) :
    localPfAux A fuel (js.map f) =
      localPfAux (fun i j ↦ A (f i) (f j)) fuel js := by sorry
