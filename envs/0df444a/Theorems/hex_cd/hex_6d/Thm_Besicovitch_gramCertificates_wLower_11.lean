-- Prove2me | Theorems.hex_cd.hex_6d.Thm_Besicovitch_gramCertificates_wLower_11
-- name    : Besicovitch.gramCertificates_wLower_11
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:38.04816+00:00
-- url     : https://prove2.me/theorems/cd6d5dc3-ef78-5001-a6ad-3a368dda434d
-- title:
--   Besicovitch: gram Certificates w Lower 11
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L442-L443
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L442-L443

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_11 :
    (gramCertificates 11).wLower = 4 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_11
