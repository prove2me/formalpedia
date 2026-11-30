-- Prove2me | Theorems.hex_78.hex_de.Thm_GlobalTheory_UnramHom_wkg_one
-- name    : GlobalTheory.UnramHom.wkg_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:17:10.619958+00:00
-- url     : https://prove2.me/theorems/78de5683-78f5-5044-9889-ddd479e38467
-- title:
--   Unram Hom: wkg one
-- statement:
--   The Unram Hom construction uses the wkg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IndexDvdClassNumber.lean#L160-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IndexDvdClassNumber.lean#L160-L170

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
import Definitions.hex_b5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexDvdClassNumber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.UnramHom

theorem GlobalTheory.UnramHom.wkg_one (D : D7) (i : D.nd.Loc) (g : GE D.nd) (m : KOG (D.nd.O i) 1) :
    WKG (chiRatO D.nd i 1) g m = m := by sorry
