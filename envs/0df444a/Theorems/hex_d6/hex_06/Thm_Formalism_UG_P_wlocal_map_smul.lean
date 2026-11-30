-- Prove2me | Theorems.hex_d6.hex_06.Thm_Formalism_UG_P_wlocal_map_smul
-- name    : Formalism.UG.P.wlocal_map_smul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:31:38.063749+00:00
-- url     : https://prove2.me/theorems/d6063739-3432-415e-96d8-9e089219834a
-- title:
--   P: wlocal map smul
-- statement:
--   The P construction uses the wlocal map smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/Wlocal.lean#L424-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/Wlocal.lean#L424-L426

import Definitions.hex_2a.hex_90.Def_Formalism_SatakeDualWeyl_StatementW
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.UG Formalism.UG.P
open Formalism.GradedWeylDivisibility
variable {R S : Type} [CommRing R] [CommRing S]

theorem Formalism.UG.P.wlocal_map_smul (φ : R →+* S) {σ : Type} (a : R) (y : MvPolynomial σ R) :
    map φ (a • y) = φ a • map φ y := by sorry
