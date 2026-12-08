-- Prove2me | Theorems.hex_52.hex_63.Thm_P2M_GlobalTheory_SphEis_CoreIsom_cT_add__d818b8ff521e
-- name    : P2M_GlobalTheory_SphEis_CoreIsom_cT_add__d818b8ff521e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T06:09:29.675967+00:00
-- url     : https://prove2.me/theorems/52636a7d-55d1-51e2-a237-8b99357a843c
-- title:
--   P2 M Global Theory Sph Eis Core Isom c T add  d818b8ff521e: P2 M Global Theory Sph Eis Core Isom c T add  d818b8ff521e
-- statement:
--   The P2 M Global Theory Sph Eis Core Isom c T add  d818b8ff521e construction uses the P2 M Global Theory Sph Eis Core Isom c T add  d818b8ff521e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoreIsometryOfFixesIsotropicFrame.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoreIsometryOfFixesIsotropicFrame.lean#L12-L14

import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_29.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoreIsometryOfFixesIsotropicFrame
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_3d.hex_1e.Thm_P2M_GlobalTheory_UnitarySplit_cT_add__9947e56985ad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
noncomputable section
open GlobalTheory GlobalTheory.SphEis GlobalTheory.SphEis.CoreIsom

theorem P2M_GlobalTheory_SphEis_CoreIsom_cT_add__d818b8ff521e {A : Type} [CommRing A] (s : A →+* A) {p q : ℕ} (X Y : Matrix (Fin p) (Fin q) A) :
    cT s (X + Y) = cT s X + cT s Y := by sorry

alias «GlobalTheory».«SphEis».«CoreIsom».«cT_add'» := P2M_GlobalTheory_SphEis_CoreIsom_cT_add__d818b8ff521e
