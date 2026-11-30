-- Prove2me | Theorems.hex_53.hex_d9.Thm_Formalism_L2_Pj_evR_eq_of_map
-- name    : Formalism.L2.Pj.evR_eq_of_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:16:50.318126+00:00
-- url     : https://prove2.me/theorems/53d917d7-6304-503a-9c13-1eef82b10604
-- title:
--   Pj: ev R eq of map
-- statement:
--   The Pj construction uses the ev R eq of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RealPtPf.lean#L89-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RealPtPf.lean#L89-L98

import Definitions.hex_9c.hex_13.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValuedUnif
import Definitions.hex_0c.hex_6d.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtGeo
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSInst
import Definitions.hex_d4.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_ComplPf
import Definitions.hex_b6.hex_3e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreProofs
import Definitions.hex_dd.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValSetAlgSubset
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7} {T : Top D}
variable (j : ℕ)
variable {D : D7} {T : Top D}

theorem Formalism.L2.Pj.evR_eq_of_map {j : ℕ}
    (hWD : EvalWD (K := T.Q.c.F) (fun S _ _ => FrPt (T.Q.Xo j) T.Q.c S) (fun φ y z => FrMap φ y z))
    {f : T.R j} (hf : IsNatural (K := T.Q.c.F) (fun S _ _ => FrPt (T.Q.Xo j) T.Q.c S) (fun φ y z => FrMap φ y z) f)
    {S : Type} [CommRing S] [Algebra T.Q.c.F S] (w : FrPt (T.Q.Xo j) T.Q.c S) (p : TRing T.Q.c.F)
    (φ : p.R →ₐ[T.Q.c.F] S) (y : FrPt (T.Q.Xo j) T.Q.c p.R) (h : FrMap φ y w) :
    evR (T.Q.Xo j) T.Q.c f w = φ (f p y) := by sorry
