-- Prove2me | Theorems.hex_65.hex_6d.Thm_Formalism_L2_Host_isGalOf_delta_of_deltaRead
-- name    : Formalism.L2.Host.isGalOf_delta_of_deltaRead
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:29:40.224834+00:00
-- url     : https://prove2.me/theorems/656d65ac-a1b0-4433-8011-5fee495f7b0c
-- title:
--   Host: is Gal Of delta of delta Read
-- statement:
--   The Host construction uses the is Gal Of delta of delta Read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharGal.lean#L78-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharGal.lean#L78-L113

import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_bc.hex_e0.Def_Formalism_LocalToGlobal_UnitaryNorms_CharGal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.ConjugateSelfDual ReciprocityTheory.Gal

theorem Formalism.L2.Host.isGalOf_delta_of_deltaRead (D : D7) (C : CharFrame D) (hstar : ∀ x : D.LL0, star (x : D.what₂.LL) ∈ D.LL0)
    (hrd : DeltaRead D C) (a : D.nd.Loc) :
    IsGalOf D a Set.univ ((Units.map (D.ntw.twist₂ a).toMonoidHom).comp (D.ntw.delta (D.ntw.twOf a)))
      (if D.ntw.twSide a then C.delAt (D.nd.l a) else (C.delAt (D.nd.l a))⁻¹) 0 := by sorry
