-- Prove2me | Theorems.hex_d4.hex_c0.Thm_Besicovitch_gramCertificates_wLower_21
-- name    : Besicovitch.gramCertificates_wLower_21
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:57.580372+00:00
-- url     : https://prove2.me/theorems/d4c0616e-6235-5feb-91bb-65e6eb892791
-- title:
--   Besicovitch: gram Certificates w Lower 21
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 21 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L562-L563
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L562-L563

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_21 :
    (gramCertificates 21).wLower = 3 / 4 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_21
