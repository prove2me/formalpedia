-- Prove2me | Theorems.hex_5d.hex_c0.Thm_P2M_DiscreteGroups_sglob_DzRed_torus_entry__0cfb27c9d35c
-- name    : P2M_DiscreteGroups_sglob_DzRed_torus_entry__0cfb27c9d35c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:57:40.085919+00:00
-- url     : https://prove2.me/theorems/5dc0e706-b906-5aeb-be79-4ac50e721439
-- title:
--   P2 M Discrete Groups sglob Dz Red torus entry  0cfb27c9d35c: P2 M Discrete Groups sglob Dz Red torus entry  0cfb27c9d35c
-- statement:
--   The P2 M Discrete Groups sglob Dz Red torus entry  0cfb27c9d35c construction uses the P2 M Discrete Groups sglob Dz Red torus entry  0cfb27c9d35c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ValUniformizerPowLt.lean#L53-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ValUniformizerPowLt.lean#L53-L62

import Mathlib
import Definitions.hex_15.hex_a3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedSupp
import Definitions.hex_75.hex_0e.Def_Development_DiscreteGroups_GlobalIrreducibility_ValUniformizerPowLt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.GLp GlobalTheory.GLq GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker GroundTheory.Automorphic
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem P2M_DiscreteGroups_sglob_DzRed_torus_entry__0cfb27c9d35c {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n : ℕ} (d : Fin n → ℤ) (a b : Fin n) (k : ℕ) (hk : d a = d b + ((k + 1 : ℕ) : ℤ)) (y : K) :
    ((Iwasawa.uniformizerUnit K ^ d a : Kˣ) : K) * y * ((Iwasawa.uniformizerUnit K ^ d b : Kˣ) : K)⁻¹ =
      (GLnLocal.uniformizer K : K) ^ (k + 1) * y := by sorry

alias «DiscreteGroups».«sglob».«DzRed».«torus_entry'» := P2M_DiscreteGroups_sglob_DzRed_torus_entry__0cfb27c9d35c
