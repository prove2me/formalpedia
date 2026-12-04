-- Prove2me | Theorems.hex_8a.hex_23.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_adms_triv
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.adms_triv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:20:50.273636+00:00
-- url     : https://prove2.me/theorems/8a233ba6-ea4e-5519-bf56-1d4a7d534366
-- title:
--   Local Lattice Bases: adms triv
-- statement:
--   The Local Lattice Bases construction uses the adms triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/AdmissibleStabilisersOfCompatibleForms.lean#L173-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/AdmissibleStabilisersOfCompatibleForms.lean#L173-L187

import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_85.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdmissibleStabilisersOfCompatibleForms
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 2000000

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.adms_triv (Tf : FormsTied D u) (c : (D.mem u).C.cls 0)
    (γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)))
    (hγ : bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ.1 ∈
      (Tf.cls 0 (Nat.zero_le _)).lev.U.map (MulAut.conj ((Tf.cls 0 (Nat.zero_le _)).y c).1).toMonoidHom) :
    γ = 1 := by sorry
