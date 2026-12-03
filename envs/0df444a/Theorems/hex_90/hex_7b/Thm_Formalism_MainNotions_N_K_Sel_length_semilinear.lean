-- Prove2me | Theorems.hex_90.hex_7b.Thm_Formalism_MainNotions_N_K_Sel_length_semilinear
-- name    : Formalism.MainNotions.N.K.Sel.length_semilinear
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:41:02.444714+00:00
-- url     : https://prove2.me/theorems/907bc848-9d1f-504d-9caa-8f4d6e41b422
-- title:
--   Sel: length semilinear
-- statement:
--   The Sel construction uses the length semilinear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/LengthSemilinear.lean#L330-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/LengthSemilinear.lean#L330-L337

import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
import Definitions.hex_a6.hex_e2.Def_Formalism_AdmissibleDesigns_InertiaActsTrivially
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_db.hex_f4.Def_Formalism_AdmissibleDesigns_LengthSemilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Sel
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations

theorem Formalism.MainNotions.N.K.Sel.length_semilinear {R S N M : Type} [CommRing R] [CommRing S] [AddCommGroup N] [Module R N]
    [AddCommGroup M] [Module S M] (e : R ≃+* S) [RingHomInvPair (e : R →+* S) (e.symm : S →+* R)]
    [RingHomInvPair (e.symm : S →+* R) (e : R →+* S)] (f : N ≃ₛₗ[(e : R →+* S)] M) :
    Module.length R N = Module.length S M := by sorry
