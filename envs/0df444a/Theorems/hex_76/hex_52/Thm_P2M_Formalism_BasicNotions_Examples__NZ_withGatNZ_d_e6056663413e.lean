-- Prove2me | Theorems.hex_76.hex_52.Thm_P2M_Formalism_BasicNotions_Examples__NZ_withGatNZ_d_e6056663413e
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_withGatNZ_d_e6056663413e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:53:05.183374+00:00
-- url     : https://prove2.me/theorems/7652d41b-4f92-5e58-b33e-dcec2ccfc107
-- title:
--   P2 M Formalism Basic Notions Examples  NZ with Gat NZ d e6056663413e: P2 M Formalism Basic Notions Examples  NZ with Gat NZ d e6056663413e
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ with Gat NZ d e6056663413e construction uses the P2 M Formalism Basic Notions Examples  NZ with Gat NZ d e6056663413e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevM.lean#L95-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevM.lean#L95-L97

import Definitions.hex_3a.hex_f8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevL
import Definitions.hex_e6.hex_22.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColA
import Definitions.hex_b6.hex_61.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevM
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField Formalism.MainNotions.Inhab
variable (D : D7) (h1 : ∀ u, Module.finrank ℂ (D.mem u).A.Mu0 = Fintype.card ((D.mem u).C.cls 0))
  (rOf : D.what₂.Word → ℕ → ℕ) (eOf : ℕ → ℕ) (bs : D.what₂.Word → ℕ → Set ↥(D.R.Psi))

theorem P2M_Formalism_BasicNotions_Examples__NZ_withGatNZ_d_e6056663413e (u w h) : ((withGatNZ D h1 rOf eOf bs).gat u w h).d = Fintype.card ((D.mem u).C.cls 0) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«withGatNZ_d» := P2M_Formalism_BasicNotions_Examples__NZ_withGatNZ_d_e6056663413e
