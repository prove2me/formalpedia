-- Prove2me | Theorems.hex_c9.hex_46.Thm_Formalism_L2_G_Pend_compat_L
-- name    : Formalism.L2.G.Pend.compat_L
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:06:17.749281+00:00
-- url     : https://prove2.me/theorems/c946da34-928c-55b7-9271-e7a84b55a9d2
-- title:
--   Pend: compat L
-- statement:
--   The Pend construction uses the compat L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/PNeZeroOL.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/PNeZeroOL.lean#L77-L79

import Definitions.hex_b6.hex_38.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_CloudBound
import Definitions.hex_bc.hex_45.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_RepTie
import Definitions.hex_fc.hex_f2.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExtWRec
import Definitions.hex_15.hex_9c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ChainFirstChainK
import Definitions.hex_4c.hex_00.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ConditionIffAdditiveMaps
import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_ee.hex_ec.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SysC
import Definitions.hex_c8.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_PNeZeroOL
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.UG Formalism.MainNotions.G Formalism.FrobeniusOrbits Formalism.MainNotions.FormalGroupSystem
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} [hp : Fact p.Prime] (D : D7) (u : D.what₂.Word) (h : D.R.MA)
  (L : IntermediateField (KO p (orderOf (zPsi D.R.toFrame h))) (Om p (orderOf (zPsi D.R.toFrame h))))
  [FiniteDimensional (KO p (orderOf (zPsi D.R.toFrame h))) L]
  (h5 : 5 ≤ p) (h2 : 2 ≤ orderOf (zPsi D.R.toFrame h)) (he : Even (orderOf (zPsi D.R.toFrame h))) (r : ℕ)
  (Lc : ColLevel D.R D.host.F D.host.E D.sp D.host.g (D.mem u).C (D.mem u).A (D.clsLat u))
  (I : LocId Lc p (nOrb (zPsi D.R.toFrame h)) (WQ p (orderOf (zPsi D.R.toFrame h))) (QQ p (orderOf (zPsi D.R.toFrame h))))
  (ψ : Formalism.L2.Herm.awayFrom₂ Lc p →* (OL p (orderOf (zPsi D.R.toFrame h)) L)ˣ) (e : ℕ)

theorem Formalism.L2.G.Pend.compat_L : Compat (gatL D u h L h5 h2 he r Lc I ψ e) (cembL D u h L h5 h2 he r Lc I ψ e)
    (fun _ => rdW p (orderOf (zPsi D.R.toFrame h))) := by sorry
