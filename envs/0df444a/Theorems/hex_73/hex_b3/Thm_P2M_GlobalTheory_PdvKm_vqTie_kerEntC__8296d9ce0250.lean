-- Prove2me | Theorems.hex_73.hex_b3.Thm_P2M_GlobalTheory_PdvKm_vqTie_kerEntC__8296d9ce0250
-- name    : P2M_GlobalTheory_PdvKm_vqTie_kerEntC__8296d9ce0250
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:21:02.834203+00:00
-- url     : https://prove2.me/theorems/73b3485c-c33b-5142-8329-10a5db568c6f
-- title:
--   P2 M Global Theory Pdv Km vq Tie ker Ent C  8296d9ce0250: P2 M Global Theory Pdv Km vq Tie ker Ent C  8296d9ce0250
-- statement:
--   The P2 M Global Theory Pdv Km vq Tie ker Ent C  8296d9ce0250 construction uses the P2 M Global Theory Pdv Km vq Tie ker Ent C  8296d9ce0250 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L681-L683
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L681-L683

import Mathlib
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.PdvKm
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions Formalism.L2.Ker
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {K : G.Consts} {Y : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl K Y cX}

theorem P2M_GlobalTheory_PdvKm_vqTie_kerEntC__8296d9ce0250 (t : KerEntTied ex) (P : Examples₂.EntPl D) (B : PlaceMatrixFamily D) (hK : KerEntHyp P t.O B Y ex.tw)
    (he : t.ent = kerEntC P t.O B hK) : t.VQTie (lam (antitone_kernelChain_nuT D)) (shh D) := by sorry

alias «GlobalTheory».«PdvKm».«vqTie_kerEntC'» := P2M_GlobalTheory_PdvKm_vqTie_kerEntC__8296d9ce0250
