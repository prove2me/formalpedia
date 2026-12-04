-- Prove2me | Theorems.hex_5f.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_val_of_mem
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.val_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:52:47.182571+00:00
-- url     : https://prove2.me/theorems/5f706556-5004-5ab5-a207-5db38d89310a
-- title:
--   Unramified Trace: val of mem
-- statement:
--   The Unramified Trace construction uses the val of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/TripMem.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/TripMem.lean#L15-L34

import Definitions.hex_91.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfPt
import Definitions.hex_c7.hex_a8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalUnitaryOfMatchingZero
import Definitions.hex_1d.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_TripMem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 4000000

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.val_of_mem (T : Forms0 D u) (v : (D.mem u).A.vT)
    (y h1 h2 : UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
    (hs1 : ∀ v', v' ≠ (T.atT.eV v).1 → bc (prV (E := D.host.E) v') h1.1 = 1)
    (hs2 : ∀ v', v' ≠ (T.atT.eV v).1 → bc (prV (E := D.host.E) v') h2.1 = 1)
    (hm : h1.1⁻¹ * h2.1 ∈ T.cls0.lev.U)
    (G : UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) → Fr D 0 (Nat.zero_le _) → ℂ)
    (hG : G ∈ AdFun T.cls0.lev (embT D)) :
    G (y * h2) = G (y * h1) := by sorry
