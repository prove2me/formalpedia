-- Prove2me | Theorems.hex_d2.hex_41.Thm_Formalism_L2_Pj_canon_eqs
-- name    : Formalism.L2.Pj.canon_eqs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:15:23.42319+00:00
-- url     : https://prove2.me/theorems/d241c0c4-8329-4428-9c2c-504a89e538ea
-- title:
--   Pj: canon eqs
-- statement:
--   The Pj construction uses the canon eqs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ParCanon.lean#L72-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ParCanon.lean#L72-L87

import Definitions.hex_2f.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_InvProofs
import Definitions.hex_97.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatumOfRecordSignature
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.Pj.canon_eqs {T T' : Core D} (h : LawsM T) (h' : LawsM T') (hc : T.Q.Canon) (hc' : T'.Q.Canon)
    (hb : T.pb = T'.pb) (j : ℕ) (hj : InR D j) :
    T.Q.H = T'.Q.H ∧ HEq T.Q.l T'.Q.l ∧ HEq T.Q.c T'.Q.c ∧ HEq (T.Q.Dw j) (T'.Q.Dw j) ∧
      HEq T.Q.eO T'.Q.eO := by sorry
